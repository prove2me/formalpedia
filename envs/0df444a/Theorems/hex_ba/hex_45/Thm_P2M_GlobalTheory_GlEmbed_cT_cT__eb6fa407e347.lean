-- Prove2me | Theorems.hex_ba.hex_45.Thm_P2M_GlobalTheory_GlEmbed_cT_cT__eb6fa407e347
-- name    : P2M_GlobalTheory_GlEmbed_cT_cT__eb6fa407e347
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:59:58.013436+00:00
-- url     : https://prove2.me/theorems/ba45cbec-c893-5023-8bd9-adcc6436e9d8
-- title:
--   P2 M Global Theory Gl Embed c T c T  eb6fa407e347: P2 M Global Theory Gl Embed c T c T  eb6fa407e347
-- statement:
--   The P2 M Global Theory Gl Embed c T c T  eb6fa407e347 construction uses the P2 M Global Theory Gl Embed c T c T  eb6fa407e347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L81-L82

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A) (J Ji : Matrix m m A)

theorem P2M_GlobalTheory_GlEmbed_cT_cT__eb6fa407e347 (hcc : ∀ x, c (c x) = x) (X : Matrix m m A) : Formalism.UG.cT c (Formalism.UG.cT c X) = X := by sorry

alias «GlobalTheory».«GlEmbed».«cT_cT'» := P2M_GlobalTheory_GlEmbed_cT_cT__eb6fa407e347
