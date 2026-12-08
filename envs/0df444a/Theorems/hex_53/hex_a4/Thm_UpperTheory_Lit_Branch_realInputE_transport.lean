-- Prove2me | Theorems.hex_53.hex_a4.Thm_UpperTheory_Lit_Branch_realInputE_transport
-- name    : UpperTheory.Lit.Branch.realInputE_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:51:48.216967+00:00
-- url     : https://prove2.me/theorems/53a44f18-9178-5b85-ba18-23e6c34abe03
-- title:
--   Branch: real Input E transport
-- statement:
--   The Branch construction uses the real Input E transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BranchPack.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BranchPack.lean#L18-L58

import Definitions.hex_1a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanSignatureFrames
import Mathlib
import Definitions.hex_d9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalDataStatement
import Definitions.hex_7a.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchDefs
import Definitions.hex_82.hex_de.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchPack
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Branch
open GlobalTheory.PackLoc

theorem UpperTheory.Lit.Branch.realInputE_transport : RealInputE → ∃ C : ℝ, 0 < C ∧
  ∀ (m k N : ℕ) (hk : m = k) (hN : N = k + 1) (e : Option (Fin k) ≃ Fin (k + 1)) (ε : Fin N → Bool) (lam : Fin N → ℝ)
    (ε' : Fin m → Bool) (mu : Fin m → ℝ) (B : ℝ),
    GlobalTheory.SepReal.Par e (fun i => ε (Fin.cast hN.symm i)) (fun i => lam (Fin.cast hN.symm i))
      (fun i => ε' (Fin.cast hk.symm i)) (fun i => mu (Fin.cast hk.symm i)) B →
    ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (π : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (σ : Matrix (Fin m) (Fin m) ℂ → (H' →L[ℂ] H')),
      Formalism.MainNotions.S.IsDS ε lam π → Formalism.MainNotions.S.IsDS ε' mu σ →
      ∃ (v₀ v : H) (g₀ : Matrix (Fin N) (Fin N) ℂ) (w' : H') (c : ℝ),
        Formalism.MainNotions.S.IsLowUnit ε lam π v₀ ∧ g₀ ∈ Formalism.MainNotions.S.UJset ε ∧ v = π g₀ v₀ ∧
        GlobalTheory.Ell.SmV (GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε)) π v ∧ GlobalTheory.Ell.SmV (GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε')) σ w' ∧
        ‖w'‖ = 1 ∧ 0 < c ∧
        (ε (((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) none) = true ∧ ∀ i, ε (((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) (some i)) = ε' i) ∧
        (∀ b : H', ∫ h, star ⟪v, π (GlobalTheory.PackLoc.embOpt ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) (Formalism.MainNotions.S.umat h)) v⟫_ℂ *
            ⟪b, σ (Formalism.MainNotions.S.umat h) w'⟫_ℂ ∂(Formalism.REAL.muG ε') = (c : ℂ) * (⟪w', w'⟫_ℂ * ⟪b, w'⟫_ℂ)) ∧
        (∀ g ∈ Formalism.MainNotions.S.UJset ε,
          Integrable (fun h => ⟪v, π (g * GlobalTheory.PackLoc.embOpt ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) (Formalism.MainNotions.S.umat h)) v⟫_ℂ)
            (Formalism.REAL.muG ε') ∧
          ∫ h, ‖⟪v, π (g * GlobalTheory.PackLoc.embOpt ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖ ∂(Formalism.REAL.muG ε') ≤
            c * GlobalTheory.SepReal.big C k B *
              Real.sqrt (∑ a, ‖g a (((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) none)‖ ^ 2) ^ (-(2 * (k : ℝ) + 7))) ∧
        (∀ X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε'), GlobalTheory.SepReal.hsn X ≤ 1 →
          Integrable (fun h => ⟪GlobalTheory.Ell.dR π (GlobalTheory.PackLoc.embOptL ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) X) v,
            π (GlobalTheory.PackLoc.embOpt ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) (Formalism.MainNotions.S.umat h)) v⟫_ℂ) (Formalism.REAL.muG ε') ∧
          ∫ h, ‖⟪GlobalTheory.Ell.dR π (GlobalTheory.PackLoc.embOptL ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) X) v,
            π (GlobalTheory.PackLoc.embOpt ((finCongr hk).optionCongr.trans (e.trans (finCongr hN.symm))) (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖ ∂(Formalism.REAL.muG ε') ≤
            c * GlobalTheory.SepReal.big C k B) ∧
        ∃ A : ℝ, ∀ g ∈ Formalism.MainNotions.S.UJset ε, ‖⟪v, π g v⟫_ℂ‖ ≤ A * GlobalTheory.SepReal.hsn g ^ (-(20 * ((k : ℝ) + 1) ^ 2)) := by sorry
