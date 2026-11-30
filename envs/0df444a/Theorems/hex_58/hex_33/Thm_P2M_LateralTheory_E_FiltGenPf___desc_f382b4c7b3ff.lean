-- Prove2me | Theorems.hex_58.hex_33.Thm_P2M_LateralTheory_E_FiltGenPf___desc_f382b4c7b3ff
-- name    : P2M_LateralTheory_E_FiltGenPf___desc_f382b4c7b3ff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:20.132035+00:00
-- url     : https://prove2.me/theorems/58330161-7290-4f64-b39b-9c3722e9e636
-- title:
--   P2 M Lateral Theory E Filt Gen Pf   desc f382b4c7b3ff: P2 M Lateral Theory E Filt Gen Pf   desc f382b4c7b3ff
-- statement:
--   The P2 M Lateral Theory E Filt Gen Pf   desc f382b4c7b3ff construction uses the P2 M Lateral Theory E Filt Gen Pf   desc f382b4c7b3ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L86-L90

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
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

theorem P2M_LateralTheory_E_FiltGenPf___desc_f382b4c7b3ff {K L I : CochainComplex C ℤ} (φ : K ⟶ L) {m n n' : ℤ} (h : m + 1 = n) (hn' : n + 1 = n')
    (α : Cochain K I m) (β : Cochain L I n) :
    δ n n' (mappingCone.descCochain φ α β h) = mappingCone.descCochain φ
      (δ m n α + n'.negOnePow • (Cochain.ofHom φ).comp β (zero_add n)) (δ n n' β) (by omega) := by sorry

alias «LateralTheory».«E».«FiltGenPf».«δ_desc» := P2M_LateralTheory_E_FiltGenPf___desc_f382b4c7b3ff
