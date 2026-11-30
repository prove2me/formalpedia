-- Prove2me | Theorems.hex_54.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_exists_frame_ring
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.exists_frame_ring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:07:32.269626+00:00
-- url     : https://prove2.me/theorems/546665db-9263-585c-9f8b-31182c9a4a1b
-- title:
--   Loc Fn: exists frame ring
-- statement:
--   The Loc Fn construction uses the exists frame ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatModelTorusRing.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatModelTorusRing.lean#L31-L49

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_6e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffRatioRegularStatement
import Definitions.hex_17.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullbackStatement
import Definitions.hex_9a.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesInvertibleChangeStatement
import Definitions.hex_87.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsSpreadFromStalkStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_66.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompatStatement
import Definitions.hex_07.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalPointSpecializesComponentStatement
import Definitions.hex_8d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionExteriorValueStatement
import Definitions.hex_e1.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRing
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.LocFn.exists_frame_ring {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] (z : Formalism.L2.Pj.FrPt Xo c S)
    (ψ : S →+* T) (x : Sp T ⟶ Xo.X) (hx : x = spMap ψ ≫ z.x) (τ : E →+* ℂ) (n : ℕ) (h : D.mult τ = n) :
    ∃ v : Fin n → (epsAt x ⟶ Xo.univ.t.G),
      (∀ i, (v i).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u τ (i.cast h.symm)) ∧
        IsEigFrame Xo.univ.t.act x ((ψ.comp (algebraMap c.F S)).comp (tauIn c τ)) v := by sorry
