-- Prove2me | Theorems.hex_9f.hex_63.Thm_Formalism_MainNotions_KappaEndpoints_nf_gen
-- name    : Formalism.MainNotions.KappaEndpoints.nf_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:21:29.036806+00:00
-- url     : https://prove2.me/theorems/9f6363f1-9eec-5907-a761-8fab3ba184a4
-- title:
--   Kappa Endpoints: nf gen
-- statement:
--   The Kappa Endpoints construction uses the nf gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L211-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L211-L238

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.MainNotions.KappaEndpoints.nf_gen (F : FlagG S r T) (F' : FlagG S r T') (hT : T ≠ 0) (hT' : T' ≠ 0) (j : ℕ) (hj : j ≤ r) (c : E)
    (h : Formalism.HermitianLatticeCounting.S6.NFFull (nfF F hT) (nfF F' hT') j hj c) :
    (∀ a : ℕ, (∃ x ∈ Isp F F', x ≠ 0 ∧ F.level x = a) ↔ (j + 1 ≤ a ∧ a ≤ r)) ∧
    (∀ a : ℕ, (∃ x ∈ Isp F F', x ≠ 0 ∧ F'.level x = a) ↔ (j + 1 ≤ a ∧ a ≤ r)) ∧
    (F'.z - c • F.z ∈ F.X ⊔ F'.X ∧ c * star c * T = T') ∧
    Dl F F' j ≠ 0 ∧
    (perpS S (F.Xplus ⊔ F'.Xplus) ⊓ F.X = Isp F F' ∧ perpS S (F.Xplus ⊔ F'.Xplus) ⊔ F.X = F.XplusPerp) ∧
    (perpS S (F.Xplus ⊔ F'.Xplus) ⊓ F'.X = Isp F F' ∧ perpS S (F.Xplus ⊔ F'.Xplus) ⊔ F'.X = F'.XplusPerp) := by sorry
