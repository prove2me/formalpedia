-- Prove2me | Theorems.hex_bf.hex_4a.Thm_GlobalTheory_ToricFactor_kMap_algebraMap
-- name    : GlobalTheory.ToricFactor.kMap_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:19:18.505494+00:00
-- url     : https://prove2.me/theorems/bf4ab65a-3e07-470d-aba3-3eeff400b888
-- title:
--   Toric Factor: k Map algebra Map
-- statement:
--   The Toric Factor construction uses the k Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L294-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L294-L297

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.ToricFactor.kMap_algebraMap (i : X.Tw) (k : ℕ) (y : X.O i) :
    kMap X i k (algebraMap (X.O i) (FractionRing (X.O i)) y) =
      algebraMap (X.Ok i k) (FractionRing (X.Ok i k)) (algebraMap (X.O i) (X.Ok i k) y) := by sorry
