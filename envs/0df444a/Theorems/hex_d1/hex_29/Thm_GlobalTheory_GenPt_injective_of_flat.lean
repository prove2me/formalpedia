-- Prove2me | Theorems.hex_d1.hex_29.Thm_GlobalTheory_GenPt_injective_of_flat
-- name    : GlobalTheory.GenPt.injective_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T22:39:16.486939+00:00
-- url     : https://prove2.me/theorems/d129469a-f33b-5d14-9ae4-44151a8831a7
-- title:
--   Gen Pt: injective of flat
-- statement:
--   The Gen Pt construction uses the injective of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericPointOfFlatLocal.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericPointOfFlatLocal.lean#L31-L48

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointOfFlatLocal
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FamilyModel_injective_of_flat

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
open GlobalTheory GlobalTheory.GenPt

theorem GlobalTheory.GenPt.injective_of_flat {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (φ : A →+* R) (hφ : φ.Flat) : Function.Injective φ := by sorry
