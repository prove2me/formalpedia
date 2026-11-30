-- Prove2me | Theorems.hex_82.hex_59.Thm_UpperTheory_V_AlgebraTools_factTorus
-- name    : UpperTheory.V.AlgebraTools.factTorus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:16:57.362998+00:00
-- url     : https://prove2.me/theorems/825986ae-1db9-5c8b-99fc-04dbb192daed
-- title:
--   Algebra Tools: fact Torus
-- statement:
--   The Algebra Tools construction uses the fact Torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwFactTorus.lean#L109-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwFactTorus.lean#L109-L120

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.factTorus :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ), ∃ F : LeviFact (iwC k n C), F.Uf = unipB k (Fin n) ∧ F.Mf = (diagT k (Fin n)).range ∧ F.Lf = unipBLower k (Fin n) ∧ F.Uf ⊓ iwC k n C = unipO k n ∧ F.Lf ⊓ iwC k n C = unipBLower k (Fin n) ⊓ KOne k (Fin n) ∧ ∀ t : Fin n → kˣ, F.NormJ (diagT k (Fin n) t) ∧ (Dom t → F.Pos (diagT k (Fin n) t)) := by sorry
