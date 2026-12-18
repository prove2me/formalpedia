-- Prove2me | Theorems.hex_8b.hex_cd.Thm_GlobalTheory_OmegaHT_charZero_functionField_model
-- name    : GlobalTheory.OmegaHT.charZero_functionField_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:15:01.300767+00:00
-- url     : https://prove2.me/theorems/8bcde4a3-1a85-5de1-b27d-7f23b70de706
-- title:
--   Omega HT: char Zero function Field model
-- statement:
--   The Omega HT construction uses the char Zero function Field model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaGeneratedOfRing.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaGeneratedOfRing.lean#L59-L70

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_ab.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalFiniteModelOfExtension
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_3e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRing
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Vert GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory.LineNorm (IsTanBasis)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.OmegaHT

theorem GlobalTheory.OmegaHT.charZero_functionField_model {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (B : Vert.Model O) : CharZero B.X.functionField := by sorry
