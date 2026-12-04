-- Prove2me | Theorems.hex_64.hex_e5.Thm_Formalism_L2_SG_Pf_WuDec_BM_wuDecay_gap
-- name    : Formalism.L2.SG.Pf.WuDec.BM.wuDecay_gap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:57:20.682372+00:00
-- url     : https://prove2.me/theorems/64e5c77c-4e4f-5d2d-b1cf-3e8c7ed8e08d
-- title:
--   BM: wu Decay gap
-- statement:
--   The BM construction uses the wu Decay gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocalUniquenessReduction.lean#L487-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocalUniquenessReduction.lean#L487-L490

import Definitions.hex_94.hex_43.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGap
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_7f.hex_71.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocalUniquenessReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.Pf.WuDec.BM
open Classical Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay

theorem Formalism.L2.SG.Pf.WuDec.BM.wuDecay_gap (hM1 : CompanionTheory.Lime.BM.UniqGap) (hB : BesselNVGap) (hC : CoefWeightedLoc) (hW : WlocExists)
    (hQK : QuotProdK) (hNU : NUnimodLoc) (hS : LocScalarStep) : Formalism.L2.SG.Pf.WuDecayOfGap := by sorry
