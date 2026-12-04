-- Prove2me | Theorems.hex_c5.hex_b8.Thm_P2M_GlobalTheory_AAUnitAway_localization_le_of_le_localization__972acbceb77a
-- name    : P2M_GlobalTheory_AAUnitAway_localization_le_of_le_localization__972acbceb77a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:10.780861+00:00
-- url     : https://prove2.me/theorems/c5b82830-1e85-57b2-9f7d-a99275dc97fc
-- title:
--   P2 M Global Theory AAUnit Away localization le of le localization  972acbceb77a: P2 M Global Theory AAUnit Away localization le of le localization  972acbceb77a
-- statement:
--   The P2 M Global Theory AAUnit Away localization le of le localization  972acbceb77a construction uses the P2 M Global Theory AAUnit Away localization le of le localization  972acbceb77a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocPAAAndPrimesNe.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocPAAAndPrimesNe.lean#L41-L48

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_NotSmallIso
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.AAUnitAway

theorem P2M_GlobalTheory_AAUnitAway_localization_le_of_le_localization__972acbceb77a {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) {I J : Submodule (𝓞 E) E}
    (h : I ≤ localization₂ P.asIdeal J) : localization₂ P.asIdeal I ≤ localization₂ P.asIdeal J := by sorry

alias «GlobalTheory».«AAUnitAway».«localization_le_of_le_localization₂» := P2M_GlobalTheory_AAUnitAway_localization_le_of_le_localization__972acbceb77a
