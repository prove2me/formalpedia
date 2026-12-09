-- Prove2me | Theorems.hex_d8.hex_38.Thm_Formalism_L2_Col_mhl_inv_mul_mem
-- name    : Formalism.L2.Col.mhl_inv_mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:20:15.92187+00:00
-- url     : https://prove2.me/theorems/d838d765-5957-532d-8ef4-8a7a6fbc08ba
-- title:
--   Col: mhl inv mul mem
-- statement:
--   The Col construction uses the mhl inv mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean#L89-L105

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

theorem Formalism.L2.Col.mhl_inv_mul_mem {v : HeightOneSpectrum (𝓞 F)} (x g g' : UAd hc n)
    (hg : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (g : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (hg' : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (g' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (h : decoOf ST SG ((x * g : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
      decoOf ST SG ((x * g' : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) :
    g⁻¹ * g' ∈ mhlKv hc n v := by sorry
