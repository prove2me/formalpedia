-- Prove2me | Theorems.hex_95.hex_b5.Thm_GlobalTheory_LevelsProd_rx_conj
-- name    : GlobalTheory.LevelsProd.rx_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:44:14.791915+00:00
-- url     : https://prove2.me/theorems/95b5c6a9-2b44-5162-8e82-4f7f8786f3ca
-- title:
--   Levels Prod: rx conj
-- statement:
--   The Levels Prod construction uses the rx conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelsReadOnProductPrimeFieldGL.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelsReadOnProductPrimeFieldGL.lean#L26-L34

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_ca.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelsProd
variable {κ κ' : Type} [CommRing κ] [CommRing κ'] {r : ℕ}

theorem GlobalTheory.LevelsProd.rx_conj (π : Equiv.Perm (Fin r)) : ∃ c : GL (Fin r) κ, ∀ u, rx κ π u = c * u * c⁻¹ := by sorry
