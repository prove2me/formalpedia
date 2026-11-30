-- Prove2me | Theorems.hex_94.hex_11.Thm_Formalism_IndefR_Fin_U1_cAq_eq
-- name    : Formalism.IndefR.Fin.U1.cAq_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:31.408366+00:00
-- url     : https://prove2.me/theorems/9411928e-7daa-53a1-bc15-fe121f73f6ce
-- title:
--   U1: c Aq eq
-- statement:
--   The U1 construction uses the c Aq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L78-L82

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.cAq_eq {K : Type*} [Field K] (φ : F →+* K) (Δ p r : F) (a b : K) :
    a * φ ((p * p + Δ * (r * r)) / nrm Δ p r) + φ Δ * (b * -φ ((2 * p * r) / nrm Δ p r)) =
      cAq (φ Δ) a b (φ p) (φ r) := by sorry
