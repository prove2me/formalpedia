-- Prove2me | Theorems.hex_be.hex_33.Thm_GlobalTheory_LevelUnique_mulVec_mem_latGHat
-- name    : GlobalTheory.LevelUnique.mulVec_mem_latGHat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:59:14.293154+00:00
-- url     : https://prove2.me/theorems/be334c6c-3f87-5c0c-98dd-7b17f23a814a
-- title:
--   Level Unique: mul Vec mem lat GHat
-- statement:
--   The Level Unique construction uses the mul Vec mem lat GHat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemLatGHat.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulVecMemLatGHat.lean#L94-L105

import Mathlib
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndex
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatGHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelUnique
variable {D : D7}

theorem GlobalTheory.LevelUnique.mulVec_mem_latGHat {V : HSp D} (N : Matrix (Fin V.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E))
    (h : ∀ z ∈ latHat V, N *ᵥ z ∈ latHat V) : ∀ z ∈ latGHat V 1, N *ᵥ z ∈ latGHat V 1 := by sorry
