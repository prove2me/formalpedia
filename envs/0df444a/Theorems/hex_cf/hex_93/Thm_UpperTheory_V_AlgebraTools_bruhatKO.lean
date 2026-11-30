-- Prove2me | Theorems.hex_cf.hex_93.Thm_UpperTheory_V_AlgebraTools_bruhatKO
-- name    : UpperTheory.V.AlgebraTools.bruhatKO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:28.422049+00:00
-- url     : https://prove2.me/theorems/cf936225-2247-5023-9087-07d5501f2e60
-- title:
--   Algebra Tools: bruhat KO
-- statement:
--   The Algebra Tools construction uses the bruhat KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwBruhatKO.lean#L319-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwBruhatKO.lean#L319-L353

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_3f.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBruhatKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.AlgebraTools.BruhatKO

theorem UpperTheory.V.AlgebraTools.bruhatKO :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), (∀ w : Equiv.Perm (Fin n), pm k n w ∈ KO k (Fin n)) ∧ ∀ g ∈ KO k (Fin n), ∃! w : Equiv.Perm (Fin n), ∃ a ∈ iwahori k (Fin n), ∃ b ∈ iwahori k (Fin n), g = a * pm k n w * b := by sorry
