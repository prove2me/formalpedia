-- Prove2me | Theorems.hex_c2.hex_e3.Thm_Formalism_L2_Col_decoOf_mul_mhlKv
-- name    : Formalism.L2.Col.decoOf_mul_mhlKv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:15:00.044784+00:00
-- url     : https://prove2.me/theorems/c2e3de2d-1202-54fc-a6ad-e1f7cae756f5
-- title:
--   Col: deco Of mul mhl Kv
-- statement:
--   The Col construction uses the deco Of mul mhl Kv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean#L75-L78

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
variable {hc n}
variable (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.decoOf_mul_mhlKv {v : HeightOneSpectrum (𝓞 F)} (hST : ∀ P ∈ ST, ¬ IsOver v P) (hSG : ∀ P ∈ SG, ¬ IsOver v P)
    (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {η : UAd hc n} (hη : η ∈ mhlKv hc n v) :
    decoOf ST SG (x * (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) = decoOf ST SG x := by sorry
