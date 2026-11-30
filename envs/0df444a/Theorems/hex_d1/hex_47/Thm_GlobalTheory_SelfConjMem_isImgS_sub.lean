-- Prove2me | Theorems.hex_d1.hex_47.Thm_GlobalTheory_SelfConjMem_isImgS_sub
-- name    : GlobalTheory.SelfConjMem.isImgS_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:11:13.216199+00:00
-- url     : https://prove2.me/theorems/d14700db-96b9-5155-a5f3-70391ed561b2
-- title:
--   Self Conj Mem: is Img S sub
-- statement:
--   The Self Conj Mem construction uses the is Img S sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L179-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L179-L232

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
variable {C : Type} [Field C] {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)

theorem GlobalTheory.SelfConjMem.isImgS_sub (hinj : Function.Injective fun x : Orb × ZMod 2 => tau x.1 x.2)
    (gm gi : Orb → ZMod 2 → Matrix (Fin 2) (Fin 2) C) (hg : ∀ o s, gi o s * gm o s = 1) {dd : ℕ}
    (X : ∀ o, RawChart C 2 (fun _ => Σ s : ZMod 2, Fin (r (tau o s))) (Fin 2 × Fin dd))
    (uv : (Σ τ : Ty, Fin (r τ)) → Fin dd → C)
    (hu : ∀ o g c x, (X o).u g c x = gm o c.1 x.1 g * uv ⟨tau o c.1, c.2⟩ x.2)
    (Q : MvPolynomial (Fin N × Var r tau) C) :
    IsImgS X pl (fun ℓ : Letter Ty r n => ℓ.2.2) (fun ℓ => uv ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.aeval (sub tau pl gm) Q) Q := by sorry
