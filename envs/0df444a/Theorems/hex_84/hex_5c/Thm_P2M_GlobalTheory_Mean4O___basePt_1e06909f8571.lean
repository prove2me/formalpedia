-- Prove2me | Theorems.hex_84.hex_5c.Thm_P2M_GlobalTheory_Mean4O___basePt_1e06909f8571
-- name    : P2M_GlobalTheory_Mean4O___basePt_1e06909f8571
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:51:13.461787+00:00
-- url     : https://prove2.me/theorems/845cae3e-9058-5f78-9bcb-4eb310353682
-- title:
--   P2 M Global Theory Mean4 O   base Pt 1e06909f8571: P2 M Global Theory Mean4 O   base Pt 1e06909f8571
-- statement:
--   The P2 M Global Theory Mean4 O   base Pt 1e06909f8571 construction uses the P2 M Global Theory Mean4 O   base Pt 1e06909f8571 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueLiesUnder.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsUniqueLiesUnder.lean#L88-L91

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeometrySectionsEqRiemannRoch
import Definitions.hex_87.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NormDetAtConstOfPlacewise
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_45.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToShimXEqShimXOfPkg
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)
variable {Φ}

theorem P2M_GlobalTheory_Mean4O___basePt_1e06909f8571 (y : Pt s) : (Φ.C _).π (basePt Φ y) = below y.y := by sorry

alias «GlobalTheory».«Mean4O».«π_basePt» := P2M_GlobalTheory_Mean4O___basePt_1e06909f8571
