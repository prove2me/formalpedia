-- Prove2me | Theorems.hex_9f.hex_d1.Thm_GlobalTheory_Mem_Col2_mv_dn
-- name    : GlobalTheory.Mem.Col2.mv_dn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:52.915715+00:00
-- url     : https://prove2.me/theorems/9fd12918-96dc-5e70-8968-dfe76dbded61
-- title:
--   Col2: mv dn
-- statement:
--   The Col2 construction uses the mv dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L279-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L279-L290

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

theorem GlobalTheory.Mem.Col2.mv_dn (p : PtY ST SG Q y) (P : ST) (hP : MoveHyp ST SG P) (hQ : ∀ w : Q, w.1 ≠ P.1 ∧ w.1 ≠ conjPrime₂ P.1)
    (hy : y.Off P.1) {g : Sp X.E n → Res P.1} (hg : (p.1.1.deco.1.dn P g).Ok) :
    (p.mv (p.1.1.deco.dn P g)).1.1.deco.1 = p.1.1.deco.1.dn P g ∧
      (p.mv (p.1.1.deco.dn P g)).1.1.1.2 = p.1.1.1.2 ∧ (p.mv (p.1.1.deco.dn P g)).1.2 = p.1.2 := by sorry
