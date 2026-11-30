-- Prove2me | Theorems.hex_4c.hex_65.Thm_GlobalTheory_SelfConjMem_cf_ne
-- name    : GlobalTheory.SelfConjMem.cf_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:48.884118+00:00
-- url     : https://prove2.me/theorems/4c65b6dd-1bc7-5eee-bf3d-ed6e8da39a3d
-- title:
--   Self Conj Mem: cf ne
-- statement:
--   The Self Conj Mem construction uses the cf ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L306-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L306-L313

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem

theorem GlobalTheory.SelfConjMem.cf_ne {C : Type} [Field C] {N n what₂ : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (pr : Fin what₂ → Fin N) (M : Fin 2 → C)
    (ρ : ℕ) (b : Fin n) (h : cf pl pr M ρ b ≠ 0) : ∃ ρ' col, b = pl (pr ρ', col) := by sorry
