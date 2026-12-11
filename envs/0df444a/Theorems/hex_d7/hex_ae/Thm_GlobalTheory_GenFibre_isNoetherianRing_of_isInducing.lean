-- Prove2me | Theorems.hex_d7.hex_ae.Thm_GlobalTheory_GenFibre_isNoetherianRing_of_isInducing
-- name    : GlobalTheory.GenFibre.isNoetherianRing_of_isInducing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T22:40:31.189167+00:00
-- url     : https://prove2.me/theorems/d7ae7d60-0e9a-5367-8f73-f2d9a6eafb90
-- title:
--   Gen Fibre: is Noetherian Ring of is Inducing
-- statement:
--   The Gen Fibre construction uses the is Noetherian Ring of is Inducing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalNoetherianGenericFiber.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalNoetherianGenericFiber.lean#L11-L45

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalNoetherianGenericFiber
import Theorems.hex_84.hex_aa.Thm_GlobalTheory_AmpUniq_isNoetherianRing_of_isInducing
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GenFibre

theorem GlobalTheory.GenFibre.isNoetherianRing_of_isInducing {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    (f : A →+* B) (hi : Topology.IsInducing (PrimeSpectrum.comap f)) (hf : f.SurjectiveOnStalks) :
    IsNoetherianRing B := by sorry
