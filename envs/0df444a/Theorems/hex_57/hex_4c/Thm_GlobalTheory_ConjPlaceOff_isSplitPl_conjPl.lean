-- Prove2me | Theorems.hex_57.hex_4c.Thm_GlobalTheory_ConjPlaceOff_isSplitPl_conjPl
-- name    : GlobalTheory.ConjPlaceOff.isSplitPl_conjPl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:38:41.237486+00:00
-- url     : https://prove2.me/theorems/574c739e-2609-597d-b249-653cef2cdebf
-- title:
--   Conj Place Off: is Split Pl conj Pl
-- statement:
--   The Conj Place Off construction uses the is Split Pl conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSet.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSet.lean#L82-L88

import Mathlib
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_a3.hex_1e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSqAbsNormOfInert
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjPlaceOff
open Formalism.HermitianLattices.Ext.L3

theorem GlobalTheory.ConjPlaceOff.isSplitPl_conjPl (D : D7) {P : PlE D.host} (h : IsSplitPl D.host P) :
    IsSplitPl D.host (conjPl D P) := by sorry
