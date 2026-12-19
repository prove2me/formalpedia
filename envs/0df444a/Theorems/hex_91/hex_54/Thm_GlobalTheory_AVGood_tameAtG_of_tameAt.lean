-- Prove2me | Theorems.hex_91.hex_54.Thm_GlobalTheory_AVGood_tameAtG_of_tameAt
-- name    : GlobalTheory.AVGood.tameAtG_of_tameAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:12:19.369486+00:00
-- url     : https://prove2.me/theorems/91545ac8-2224-5395-85ee-5e45b7c8e7d3
-- title:
--   AVGood: tame At G of tame At
-- statement:
--   The AVGood construction uses the tame At G of tame At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompAtEqOneOfTameAt.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompAtEqOneOfTameAt.lean#L22-L26

import Mathlib
import Definitions.hex_a2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfMemSupport
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponentStatement
import Definitions.hex_56.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterSplitPlaceComponentUniqueStatement
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompAtEqOneOfTameAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AVGood

theorem GlobalTheory.AVGood.tameAtG_of_tameAt (D : D7) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E)
    (h : ∀ (i : D.nd.Loc) (j : Fin D.R.m) (k : Fin 2) (v : D.nd.PlG k), (tup (D.nd.mu i) j).TameAt (D.naut.plGw k v)) :
    TameAtG D tup := by sorry
