-- Prove2me | Theorems.hex_6d.hex_2a.Thm_GlobalTheory_Mem_Col2_mv_up
-- name    : GlobalTheory.Mem.Col2.mv_up
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:50.614399+00:00
-- url     : https://prove2.me/theorems/6d2a944b-8c11-5785-8eb4-71e9e29256e3
-- title:
--   Col2: mv up
-- statement:
--   The Col2 construction uses the mv up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L266-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L266-L276

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop) (T : ℕ)
variable {y}

theorem GlobalTheory.Mem.Col2.mv_up (p : PtY ST SG Q y) (P : ST) (hP : MoveHyp ST SG P)
    (hT : (T : 𝓞 X.E) ∈ P.1.asIdeal ∧ (T : 𝓞 X.E) ∉ P.1.asIdeal ^ 2) (hQ : ∀ w : Q, w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1)
    (hy : y.Off P.1) {x : Sp X.E n} (hx : x ∈ p.1.1.deco.1.N) (hf : p.1.1.deco.1.f P x = 1) :
    (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)).1.1.deco.1 = p.1.1.deco.1.up P (T : 𝓞 X.E) x ∧
      (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)).1.1.1.2 = p.1.1.1.2 ∧ (p.mv (p.1.1.deco.up P (T : 𝓞 X.E) x)).1.2 = p.1.2 := by sorry
