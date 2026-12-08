-- Prove2me | Theorems.hex_b1.hex_aa.Thm_Formalism_L2_Col_vdil_eq_put
-- name    : Formalism.L2.Col.vdil_eq_put
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:34.45435+00:00
-- url     : https://prove2.me/theorems/b1aa4964-fff3-5b5e-ace7-301d8536ec6e
-- title:
--   Col: vdil eq put
-- statement:
--   The Col construction uses the vdil eq put property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L67-L80

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.vdil_eq_put (v : HeightOneSpectrum (𝓞 F)) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h : ∀ v', v' ≠ v → bc (prV (E := E) v') x = 1) : x = rll_put n v (bc (prV (E := E) v) x) := by sorry
