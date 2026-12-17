-- Prove2me | Theorems.hex_84.hex_2a.Thm_GlobalTheory_ShFam_GalCarry_Corr_side_exists
-- name    : GlobalTheory.ShFam.GalCarry.Corr.side_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:58.476524+00:00
-- url     : https://prove2.me/theorems/842a9e40-4cee-5c11-9eb6-44a2efcfedf4
-- title:
--   Corr: side exists
-- statement:
--   The Corr construction uses the side exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CorrespondenceStatement.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CorrespondenceStatement.lean#L16-L26

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
import Definitions.hex_ea.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointLiftStatement
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointRelationStatement
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeLiftUniqueClosedPointStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalksStatement
import Definitions.hex_64.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointRelationOfMorphismStatement
import Definitions.hex_29.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr

theorem GlobalTheory.ShFam.GalCarry.Corr.side_exists {F : Type} [Field F] [CharZero F] {I I' : Type} {Y : I → Var F} {Y' : I' → Var F}
    (Rel : ∀ (K : Type) [Field K] (i : I) (i' : I'), (Sp K ⟶ (Y i).X) → (Sp K ⟶ (Y' i').X) → Prop) (h : Side Y Y' Rel) (i : I) :
    ∃ (i' : I') (φ : (Y i).X ⟶ (Y' i').X), φ ≫ (Y' i').str = (Y i).str ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (p : Sp K ⟶ (Y i).X), Rel K i i' p (p ≫ φ) := by sorry
