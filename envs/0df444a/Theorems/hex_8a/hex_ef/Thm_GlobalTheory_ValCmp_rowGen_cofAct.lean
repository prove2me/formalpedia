-- Prove2me | Theorems.hex_8a.hex_ef.Thm_GlobalTheory_ValCmp_rowGen_cofAct
-- name    : GlobalTheory.ValCmp.rowGen_cofAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:43:17.008902+00:00
-- url     : https://prove2.me/theorems/8aef999f-dba1-51e2-9471-1ca22afc4edb
-- title:
--   Val Cmp: row Gen cof Act
-- statement:
--   The Val Cmp construction uses the row Gen cof Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorTwistRelationRowDivSwap.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CofactorTwistRelationRowDivSwap.lean#L57-L75

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CofactorTwistRelationRowDivSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp
noncomputable section
open GlobalTheory GlobalTheory.ValCmp

theorem GlobalTheory.ValCmp.rowGen_cofAct (R : Type) [CommRing R] (n : ℕ) (a b : Fin n) (hab : a ≠ b) (f : MP R n) :
    rowGen R (n := n) b a (cofAct R n f) =
      ((rowGen R (n := n) a b f).map (cofAct R n).toRingHom).comp (Polynomial.C (-1) * Polynomial.X) := by sorry
