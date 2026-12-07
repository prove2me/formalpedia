-- Prove2me | Theorems.hex_9e.hex_61.Thm_GlobalTheory_Mem_UnitPairing_isPolyFn_pairing
-- name    : GlobalTheory.Mem.UnitPairing.isPolyFn_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:01:29.031722+00:00
-- url     : https://prove2.me/theorems/9e6184dc-a6e4-5526-9259-d2ae7f7dadb1
-- title:
--   Unit Pairing: is Poly Fn pairing
-- statement:
--   The Unit Pairing construction uses the is Poly Fn pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolynomialFrameMapsBounded.lean#L68-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolynomialFrameMapsBounded.lean#L68-L83

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_62.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonNonzeroOfPolynomialOnRealLinesStatement
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPureTensorsSeparateTensorProductStatement
import Definitions.hex_f1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialFrameMapsBounded
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnitPairing
variable {D : D7} {V V' : HSp D} {S S' : D.what₂.Tau → SPar} (M : DSModel V S) (M' : DSModel V' S')

theorem GlobalTheory.Mem.UnitPairing.isPolyFn_pairing (L : SmT M' →ₗ[ℂ] SmT M) (a b : M.Vec) (a' b' : M'.Vec) :
    IsPolyFn fun s => pairing M M' L (a + (s : ℂ) • b) (a' + (s : ℂ) • b') := by sorry
