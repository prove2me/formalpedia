-- Prove2me | Theorems.hex_b6.hex_a6.Thm_CrystallineSemistableComparison_Pb_frac_deriv
-- name    : CrystallineSemistableComparison.Pb.frac_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:55.797001+00:00
-- url     : https://prove2.me/theorems/b6a6339b-ae8f-530c-84df-a9d06f1e0728
-- title:
--   Pb: frac deriv
-- statement:
--   The Pb construction uses the frac deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/TorusMemFldF.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/TorusMemFldF.lean#L15-L52

import Mathlib
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Definitions.hex_7c.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTraceStatement
import Definitions.hex_aa.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidFinPf
import Definitions.hex_7a.hex_7b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_TorusMemFldF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}

theorem CrystallineSemistableComparison.Pb.frac_deriv (D : Derivation K R R) :
    ∃ D' : Derivation K (FractionRing R) (FractionRing R),
      ∀ r, D' (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (D r) := by sorry
