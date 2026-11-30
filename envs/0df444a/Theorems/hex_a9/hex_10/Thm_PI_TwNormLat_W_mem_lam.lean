-- Prove2me | Theorems.hex_a9.hex_10.Thm_PI_TwNormLat_W_mem_lam
-- name    : PI.TwNormLat.W.mem_lam
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:17:23.729576+00:00
-- url     : https://prove2.me/theorems/a91058fb-5b6a-4a78-9163-ecab562e31a5
-- title:
--   W: mem lam
-- statement:
--   The W construction uses the mem lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedNormLattice/UniformContinuityGaloisGroup.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedNormLattice/UniformContinuityGaloisGroup.lean#L136-L142

import Definitions.hex_aa.hex_1b.Def_Formalism_PeriodIntegrals_TwNormLat
import Definitions.hex_33.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedNormLattice_UniformContinuityGaloisGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwNormLat PI.TwNormLat.W
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem PI.TwNormLat.W.mem_lam (N c : ℕ) (v : Sp E (N + c)) :
    v ∈ LocE.lamY P (Ideal.absNorm P.asIdeal) N c 0 ↔ ∀ l, IntAt P (v l) := by sorry
