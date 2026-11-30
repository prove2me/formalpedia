-- Prove2me | Theorems.hex_5f.hex_4b.Thm_GroundTheory_Global_Elliptic_eq_zero_of_finsum_eq_zero_nat
-- name    : GroundTheory.Global.Elliptic.eq_zero_of_finsum_eq_zero_nat
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:39:23.429278+00:00
-- url     : https://prove2.me/theorems/5f4bd231-9ff7-42c5-9b56-3ab20f4f90b4
-- title:
--   Elliptic: eq zero of finsum eq zero nat
-- statement:
--   The Elliptic construction uses the eq zero of finsum eq zero nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/EllipticDegree.lean#L194-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/EllipticDegree.lean#L194-L199

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_33.hex_69.Def_GroundTheory_GlobalFields_ComplexMultiplication_Residue
import Definitions.hex_fb.hex_c8.Def_GroundTheory_GlobalFields_ComplexMultiplication_ResidueTheorem
import Definitions.hex_49.hex_96.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticResidues
import Definitions.hex_e3.hex_d2.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L : PeriodPair}

theorem GroundTheory.Global.Elliptic.eq_zero_of_finsum_eq_zero_nat {α : Type*} {u : α → ℕ} (hu : (Function.support u).Finite)
    (h : ∑ᶠ x, u x = 0) (x : α) : u x = 0 := by sorry
