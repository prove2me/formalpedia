-- Prove2me | Theorems.hex_a7.hex_a2.Thm_Formalism_L2_Col_qth_mem_JQ
-- name    : Formalism.L2.Col.qth_mem_JQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T01:04:26.100575+00:00
-- url     : https://prove2.me/theorems/a7a23e16-7843-5a6e-aef6-a7a58564afae
-- title:
--   Col: qth mem JQ
-- statement:
--   The Col construction uses the qth mem JQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthConjClose.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthConjClose.lean#L40-L53

import Definitions.hex_99.hex_fd.Def_Formalism_LocalToGlobal_Columns_QthPrincInv
import Definitions.hex_81.hex_68.Def_Formalism_LocalToGlobal_Columns_QthConjClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : (q : E) ≠ 0)
include hq0

theorem Formalism.L2.Col.qth_mem_JQ {n c : ℕ} (kj : ℕ) (y : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (hy : QClose P q y) (hy' : QClose P q y⁻¹) :
    y ∈ LocE.JQ P q kj n c := by sorry
