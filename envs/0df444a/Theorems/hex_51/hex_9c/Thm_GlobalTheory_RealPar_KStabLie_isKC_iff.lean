-- Prove2me | Theorems.hex_51.hex_9c.Thm_GlobalTheory_RealPar_KStabLie_isKC_iff
-- name    : GlobalTheory.RealPar.KStabLie.isKC_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:26.876147+00:00
-- url     : https://prove2.me/theorems/519c5980-0a49-5301-86e9-cc9f65998c5a
-- title:
--   KStab Lie: is KC iff
-- statement:
--   The KStab Lie construction uses the is KC iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FiniteDimKStableSubspaceKFiniteLie.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FiniteDimKStableSubspaceKFiniteLie.lean#L21-L41

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.KStabLie
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.KStabLie.isKC_iff (X : Mat p q) : IsKC X ↔ X * Jm p q = Jm p q * X := by sorry
