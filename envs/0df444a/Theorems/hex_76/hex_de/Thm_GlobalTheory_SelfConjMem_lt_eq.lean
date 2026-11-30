-- Prove2me | Theorems.hex_76.hex_de.Thm_GlobalTheory_SelfConjMem_lt_eq
-- name    : GlobalTheory.SelfConjMem.lt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:19.283078+00:00
-- url     : https://prove2.me/theorems/76de877e-f4f4-55f4-ad6d-b9191e1ff8fa
-- title:
--   Self Conj Mem: lt eq
-- statement:
--   The Self Conj Mem construction uses the lt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L138-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L138-L149

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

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
variable {C : Type} [Field C] {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)
omit [Fintype Orb]

theorem GlobalTheory.SelfConjMem.lt_eq (hinj : Function.Injective fun x : Orb × ZMod 2 => tau x.1 x.2) {ρ ρ' : Fin N} {w w' : Var r tau}
    {col col' : Fin 2} (h : lt tau pl ρ w col = lt tau pl ρ' w' col') :
    ρ = ρ' ∧ col = col' ∧ w' = ⟨w.1, w'.2.1, w.2.2⟩ := by sorry
