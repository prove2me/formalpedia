-- Prove2me | Theorems.hex_b9.hex_db.Thm_P2M_Formalism_L2_LocGap_Gal_exists_pow__E_45bb50851969
-- name    : P2M_Formalism_L2_LocGap_Gal_exists_pow__E_45bb50851969
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:54:54.921632+00:00
-- url     : https://prove2.me/theorems/b9dbfc44-5c12-44c5-a50d-6034c3f9eefe
-- title:
--   P2 M Formalism L2 Loc Gap Gal exists pow  E 45bb50851969: P2 M Formalism L2 Loc Gap Gal exists pow  E 45bb50851969
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal exists pow  E 45bb50851969 construction uses the P2 M Formalism L2 Loc Gap Gal exists pow  E 45bb50851969 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L68-L72

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal_exists_pow__E_45bb50851969 (K : FinExt l) (τ : ↥(K0 K) →ₐ[ℚ_[l]] Om l) :
    ∃ i < Module.finrank ℚ_[l] ↥(K0 K), ∀ x, τ x = (((σE K ^ i) x : ↥(K0 K)) : Om l) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«exists_pow_σE» := P2M_Formalism_L2_LocGap_Gal_exists_pow__E_45bb50851969
