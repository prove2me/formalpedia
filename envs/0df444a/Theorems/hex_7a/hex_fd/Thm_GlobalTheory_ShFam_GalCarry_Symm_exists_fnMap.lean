-- Prove2me | Theorems.hex_7a.hex_fd.Thm_GlobalTheory_ShFam_GalCarry_Symm_exists_fnMap
-- name    : GlobalTheory.ShFam.GalCarry.Symm.exists_fnMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:57.015658+00:00
-- url     : https://prove2.me/theorems/7afd5c50-76a8-5c3f-8a7d-23613723872d
-- title:
--   Symm: exists fn Map
-- statement:
--   The Symm construction uses the exists fn Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIsoSymm.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIsoSymm.lean#L17-L25

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_1d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIsoSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Symm
variable {F : Type} [Field F] {Y Y' : Var F}

theorem GlobalTheory.ShFam.GalCarry.Symm.exists_fnMap (f : Y.X ⟶ Y'.X) [IsOpenImmersion f] :
    ∃ ψ : Y'.Fn →+* Y.Fn, genericPt Y ≫ f = spMap ψ ≫ genericPt Y' := by sorry
