-- Prove2me | Theorems.hex_bc.hex_bc.Thm_P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
-- name    : P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:54:10.939658+00:00
-- url     : https://prove2.me/theorems/bcbcf7f0-2d5a-5678-b2e3-2dda7fc30100
-- title:
--   P2 M Global Theory Mean4 O Cover   eq fn Map 055c26aa0ab5: P2 M Global Theory Mean4 O Cover   eq fn Map 055c26aa0ab5
-- statement:
--   The P2 M Global Theory Mean4 O Cover   eq fn Map 055c26aa0ab5 construction uses the P2 M Global Theory Mean4 O Cover   eq fn Map 055c26aa0ab5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverFunctionFieldMapEq.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverFunctionFieldMapEq.lean#L12-L30

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_a1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cover

theorem P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5 {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) :
    ∃ hη : V.π (genericPoint V.G) ⤳ genericPoint Y.X, V.φ = GlobalTheory.TrueGeo.SmallSec.fnMap V.π hη := by sorry

alias «GlobalTheory».«Mean4O».«Cover».«φ_eq_fnMap» := P2M_GlobalTheory_Mean4O_Cover___eq_fnMap_055c26aa0ab5
