-- Prove2me | Theorems.hex_a8.hex_20.Thm_P2M_LateralTheory_E_FiltGenPf___desc_fromSingle_c0dbec8c6a62
-- name    : P2M_LateralTheory_E_FiltGenPf___desc_fromSingle_c0dbec8c6a62
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:58.481139+00:00
-- url     : https://prove2.me/theorems/a8208a73-9e64-4d91-a471-2d3e17242431
-- title:
--   P2 M Lateral Theory E Filt Gen Pf   desc from Single c0dbec8c6a62: P2 M Lateral Theory E Filt Gen Pf   desc from Single c0dbec8c6a62
-- statement:
--   The P2 M Lateral Theory E Filt Gen Pf   desc from Single c0dbec8c6a62 construction uses the P2 M Lateral Theory E Filt Gen Pf   desc from Single c0dbec8c6a62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L38-L49

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
import Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc
import Theorems.hex_e2.hex_a3.Thm_LateralTheory_E_t_E2Cut_IT_qc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.FiltGenPf
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem P2M_LateralTheory_E_FiltGenPf___desc_fromSingle_c0dbec8c6a62 {X Y : C} {I : CochainComplex C ℤ} (k : ℤ) (h : X ⟶ Y) {m m' qa qb qc : ℤ}
    (hm : m + 1 = m') (a : X ⟶ I.X qa) (b : Y ⟶ I.X qb) (ha : k + (m - 1) = qa) (hb : k + m = qb)
    (hc : k + m' = qc) :
    δ m m' (mappingCone.descCochain ((singleFunctor C k).map h) (Cochain.fromSingleMk a ha)
      (Cochain.fromSingleMk b hb) (by lia)) =
    mappingCone.descCochain ((singleFunctor C k).map h)
      (Cochain.fromSingleMk (a ≫ I.d qa qb + m'.negOnePow • (h ≫ b)) hb)
      (Cochain.fromSingleMk (b ≫ I.d qb qc) hc) (by lia) := by sorry

alias «LateralTheory».«E».«FiltGenPf».«δ_desc_fromSingle» := P2M_LateralTheory_E_FiltGenPf___desc_fromSingle_c0dbec8c6a62
