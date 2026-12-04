-- Prove2me | Theorems.hex_9f.hex_9c.Thm_Formalism_L2_SG_DataCut_dom_points
-- name    : Formalism.L2.SG.DataCut.dom_points
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:55:22.982054+00:00
-- url     : https://prove2.me/theorems/9f9cfc2a-41ac-5265-ac35-879e7ce4ef26
-- title:
--   Data Cut: dom points
-- statement:
--   The Data Cut construction uses the dom points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DataCut.lean#L761-L894
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DataCut.lean#L761-L894

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_96.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensitySumsAndDomination
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataCut
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.DataCut.dom_points (hN : SupportG.NormProd D) {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p)
    (hrows : IsRowReps D F0 what₂) {nc : ℝ} (hnc : 0 < nc) (vR : TermDef.Term D u u' F0 what₂ → ℝ)
    {κ : TermDef.Term D u u' F0 what₂ → ℕ} (hκ : RowLabel κ) (hTF : TermDef.TermsAtFinite D u u')
    (hsig : (VS D).SigOK) {θ0 : ∀ p, Option ((M p).Cls D.R.rS)}
    (hU : ∀ w : Point D.host.E (D.R.rS + 1),
      (∃ S : Finset (PlF D), Formalism.L2.SG.Pf.UnramOff M δ (D.mem u).A.T (D.mem u').A.T θ0 S w) ∧
        ∀ p, Formalism.L2.SG.Pf.BBsq M δ (D.mem u).A.T (D.mem u').A.T p w)
    {th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)} {dn : TermDef.Term D u u' F0 what₂ → ℝ}
    (hres : ∀ γ w, EligAt γ w → Formalism.L2.SG.Pf.Restricted θ0 (th γ)) (sd : ℝ) (hsd : 0 ≤ sd)
    (hdn : ∀ γ w, EligAt γ w → dn γ ≤ sd) (hPS : PartnerSumC δ M vR th) (hFC : FiberCntC δ M vR nc th dn)
    {ι : Type} [Fintype ι] (w : ι → Point D.host.E (D.R.rS + 1)) :
    (Matrix.of fun x y => (sd : ℂ) * KtopG M δ (D.mem u).A.T (D.mem u').A.T (w x) (w y) -
      ∑' ρ, chat vR κ nc ρ (w x) * star (chat vR κ nc ρ (w y))).PosSemidef := by sorry
