-- Prove2me | Theorems.hex_c2.hex_73.Thm_GlobalTheory_SelfConjMem_sub_minor
-- name    : GlobalTheory.SelfConjMem.sub_minor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:37.284805+00:00
-- url     : https://prove2.me/theorems/c273d126-0d3f-5a41-a5c4-2b07859953f3
-- title:
--   Self Conj Mem: sub minor
-- statement:
--   The Self Conj Mem construction uses the sub minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L324-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L324-L351

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub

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
variable {C : Type} [Field C] {V : VF C} {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) (gm : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C)
  {J : Orb → Fin 2 → Type} [∀ o g, Fintype (J o g)]
  (X : ∀ o, RowData C V 2 (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) (J o)) (F : ∀ o, RF.Flag (X o))
omit [Fintype Orb]

theorem GlobalTheory.SelfConjMem.sub_minor (hty : ∀ o g c, ((X o).G g).ty (Sum.inl c) = c.1 + sh g)
    (hen : ∀ o g a q, (((F o).en g a q).2 : ℕ) = q) (o : Orb) {what₂ : ℕ} (pr : Fin what₂ → Fin N) (g : Fin 2)
    (s : ZMod 2) (k : ℕ) (hk : k ≤ r (tau o s)) (hr : k ≤ what₂) :
    MvPolynomial.aeval (sub tau pl gm) (toAll (I := fun (o : Orb) (_ : Fin 2) => Σ s : ZMod 2, Fin (r (tau o s))) o
      (MvPolynomial.rename (fun x : Fin what₂ × WV (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) => (pr x.1, x.2))
        (MvPolynomial.rename ((F o).letter g (s + sh g)) (minorK C what₂ ((X o).rkF g (s + sh g)) k)))) =
      (Matrix.of fun ρ i : Fin k => ∑ b, MvPolynomial.C (cf pl pr (fun col => gm o s col g) ρ b) *
        (MvPolynomial.X ⟨tau o s, Fin.castLE hk i, b⟩ : MvPolynomial (Letter Ty r n) C)).det := by sorry
