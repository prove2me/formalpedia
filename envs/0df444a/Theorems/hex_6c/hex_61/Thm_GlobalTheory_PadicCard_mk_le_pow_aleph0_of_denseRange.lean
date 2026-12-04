-- Prove2me | Theorems.hex_6c.hex_61.Thm_GlobalTheory_PadicCard_mk_le_pow_aleph0_of_denseRange
-- name    : GlobalTheory.PadicCard.mk_le_pow_aleph0_of_denseRange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:16:02.40112+00:00
-- url     : https://prove2.me/theorems/6c61b14f-2674-5c9f-b585-47b0070bea61
-- title:
--   Padic Card: mk le pow aleph0 of dense Range
-- statement:
--   The Padic Card construction uses the mk le pow aleph0 of dense Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardPadicAlgClPadicComplexEqComplex.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardPadicAlgClPadicComplexEqComplex.lean#L11-L24

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPadicAlgClPadicComplexEqComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
open Cardinal Filter Topology
open GlobalTheory GlobalTheory.PadicCard

theorem GlobalTheory.PadicCard.mk_le_pow_aleph0_of_denseRange {D X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [T2Space X] (f : D → X) (hf : DenseRange f) : #X ≤ #D ^ ℵ₀ := by sorry
