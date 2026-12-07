-- Prove2me | Theorems.hex_52.hex_54.Thm_UpperTheory_Gal_Int_Geo_grEx_of
-- name    : UpperTheory.Gal.Int.Geo.grEx_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:35:25.513243+00:00
-- url     : https://prove2.me/theorems/5254c39b-5084-524f-ae61-84726ea648bd
-- title:
--   Geo: gr Ex of
-- statement:
--   The Geo construction uses the gr Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FlagBasis.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FlagBasis.lean#L56-L62

import Mathlib
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_ca.hex_29.Def_Development_EtaleCohomology_WeilConjectures_StabPf
import Definitions.hex_c1.hex_7e.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SplitsSelfOfIso
import Definitions.hex_33.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FlagBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField GlobalTheory.EtC GlobalTheory.Et TensorProduct Polynomial
open GlobalTheory.GalV (HTower Htot hop galV galTot)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo

theorem UpperTheory.Gal.Int.Geo.grEx_of (h1 : FlagEx) (h2 : FlagBasis) (h3 : FlagMove) (h4 : GrHom) (h5 : GrSS) : GrEx := by sorry
