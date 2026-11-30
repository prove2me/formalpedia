-- Prove2me | Theorems.hex_9a.hex_5b.Thm_P2M_GlobalTheory_ToricFactor_res_art__04534b59e6ca
-- name    : P2M_GlobalTheory_ToricFactor_res_art__04534b59e6ca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:29:40.109078+00:00
-- url     : https://prove2.me/theorems/9a5b1155-4139-5835-9696-4cd8270e3df1
-- title:
--   P2 M Global Theory Toric Factor res art  04534b59e6ca: P2 M Global Theory Toric Factor res art  04534b59e6ca
-- statement:
--   The P2 M Global Theory Toric Factor res art  04534b59e6ca construction uses the P2 M Global Theory Toric Factor res art  04534b59e6ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L205-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L205-L207

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}

theorem P2M_GlobalTheory_ToricFactor_res_art__04534b59e6ca {i : X.Tw} {Q Q' : Finset (PlE D.host)} (h : Q' ⊆ Q) (g : GE N) :
    X.res i Q Q' h (X.art i Q g) = X.art i Q' g := by sorry

alias «GlobalTheory».«ToricFactor».«res_art'» := P2M_GlobalTheory_ToricFactor_res_art__04534b59e6ca
