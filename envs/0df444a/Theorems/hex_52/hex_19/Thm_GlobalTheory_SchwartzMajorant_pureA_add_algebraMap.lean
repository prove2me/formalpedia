-- Prove2me | Theorems.hex_52.hex_19.Thm_GlobalTheory_SchwartzMajorant_pureA_add_algebraMap
-- name    : GlobalTheory.SchwartzMajorant.pureA_add_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:02.713192+00:00
-- url     : https://prove2.me/theorems/5219e2db-9d83-5034-9df8-d210e360d4c8
-- title:
--   Schwartz Majorant: pure A add algebra Map
-- statement:
--   The Schwartz Majorant construction uses the pure A add algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSummableMajorantAdelicSchwartzLocallyUnifo.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSummableMajorantAdelicSchwartzLocallyUnifo.lean#L14-L25

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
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
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.SchwartzMajorant
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SchwartzMajorant.pureA_add_algebraMap {κ : Type} (f : (κ → mixedEmbedding.mixedSpace F) → ℂ)
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (ξ : κ → F) (x : κ → AdeleRing (𝓞 F) F) :
    GlobalTheory.WeilM.pureA F f g (fun j => algebraMap F (AdeleRing (𝓞 F) F) (ξ j) + x j) =
      f ((fun j => mixedEmbedding F (ξ j)) + fun j => InfiniteAdeleRing.ringEquiv_mixedSpace F (x j).1) *
      g ((fun j => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ j)) + fun j => (x j).2) := by sorry
