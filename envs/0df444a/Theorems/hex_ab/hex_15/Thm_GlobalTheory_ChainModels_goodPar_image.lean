-- Prove2me | Theorems.hex_ab.hex_15.Thm_GlobalTheory_ChainModels_goodPar_image
-- name    : GlobalTheory.ChainModels.goodPar_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:08:36.514807+00:00
-- url     : https://prove2.me/theorems/ab1545c8-0232-5d5d-9982-610bc46ed00e
-- title:
--   Chain Models: good Par image
-- statement:
--   The Chain Models construction uses the good Par image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodParParBLast.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodParParBLast.lean#L15-L35

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_83.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParDualPar
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodParameterFirstSpace
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_b9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodParParBLast
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainModels
open Finset GlobalTheory.SignedHC GlobalTheory.ContragredientPar

theorem GlobalTheory.ChainModels.goodPar_image {ι : Type} [Fintype ι] {n p q : ℕ} (f : ι → ℚ × Bool) (hf : Function.Injective fun a => (f a).1)
    (hn : Fintype.card ι = n) (hc : ∀ a, ∃ z : ℤ, (f a).1 = ((n : ℚ) - 1) / 2 + z)
    (hq : (univ.filter fun a => (f a).2 = false).card = q) (hpq : p + q = n) : GoodPar n p q (univ.image f) := by sorry
