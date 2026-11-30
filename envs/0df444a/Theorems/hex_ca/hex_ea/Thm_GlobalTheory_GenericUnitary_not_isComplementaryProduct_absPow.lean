-- Prove2me | Theorems.hex_ca.hex_ea.Thm_GlobalTheory_GenericUnitary_not_isComplementaryProduct_absPow
-- name    : GlobalTheory.GenericUnitary.not_isComplementaryProduct_absPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:11.79311+00:00
-- url     : https://prove2.me/theorems/caea2a9a-780b-50c9-adbc-7011b44af9f8
-- title:
--   Generic Unitary: not is Complementary Product abs Pow
-- statement:
--   The Generic Unitary construction uses the not is Complementary Product abs Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsComplementaryProductAbsPow.lean#L42-L51

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open GlobalTheory GlobalTheory.GenericUnitary
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GenericUnitary.not_isComplementaryProduct_absPow {s : ℝ} (hs : s ≠ 0) :
    ¬ IsComplementaryProduct (detRep (Fin 1) (absPow k s)) := by sorry
