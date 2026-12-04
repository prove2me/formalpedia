-- Prove2me | Theorems.hex_a4.hex_19.Thm_Formalism_L2_SG_DataCut_rows_pair
-- name    : Formalism.L2.SG.DataCut.rows_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:59:10.804312+00:00
-- url     : https://prove2.me/theorems/a419835b-c4ae-5786-b54b-ea7523b882f7
-- title:
--   Data Cut: rows pair
-- statement:
--   The Data Cut construction uses the rows pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DataCut.lean#L674-L752
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DataCut.lean#L674-L752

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

theorem Formalism.L2.SG.DataCut.rows_pair {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (vR : TermDef.Term D u u' F0 what₂ → ℝ) {κ : TermDef.Term D u u' F0 what₂ → ℕ} (hκ : RowLabel κ) (nc : ℝ)
    {th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)} (hPS : PartnerSumC δ M vR th)
    (wx wy : Point D.host.E (D.R.rS + 1)) (Γx Γy : Finset (TermDef.Term D u u' F0 what₂))
    (hΓx : ∀ t, t ∈ Γx ↔ EligAt t wx) (hΓy : ∀ t, t ∈ Γy ↔ EligAt t wy)
    (hGy : Gpt (D.mem u).A.T (D.mem u').A.T wy ≠ 0) :
    ∑' ρ, chat vR κ nc ρ wx * star (chat vR κ nc ρ wy) =
      (∑ t ∈ Γx, (PairVal.massTerm t : ℂ) * PairVal.cAt vR t wx *
          star (BBG M δ (D.mem u).A.T (D.mem u').A.T wy (kind wx) (th t))) /
        (((Real.sqrt (n0 nc (D.mem u).A.T (D.mem u').A.T wx) : ℝ) : ℂ) *
          ((Real.sqrt (n0 nc (D.mem u).A.T (D.mem u').A.T wy) : ℝ) : ℂ)) := by sorry
