-- Prove2me | Theorems.hex_9a.hex_73.Thm_GroundTheory_Global_HeckeCharacter_not_exists_cpow_of_isOfFinOrder
-- name    : GroundTheory.Global.HeckeCharacter.not_exists_cpow_of_isOfFinOrder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:36.820474+00:00
-- url     : https://prove2.me/theorems/9a73e37b-e7fb-550f-b594-098b09d3449c
-- title:
--   Hecke Character: not exists cpow of is Of Fin Order
-- statement:
--   The Hecke Character construction uses the not exists cpow of is Of Fin Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L68-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L68-L89

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
open GroundTheory GroundTheory.Global
open GroundTheory.LocalField
open GroundTheory.Global.HeckeCharacter
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.HeckeCharacter.not_exists_cpow_of_isOfFinOrder (ψ : HeckeCharacter K) (hψ : IsOfFinOrder ψ) (hne : ψ ≠ 1) :
    ¬ ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (ψ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by sorry
