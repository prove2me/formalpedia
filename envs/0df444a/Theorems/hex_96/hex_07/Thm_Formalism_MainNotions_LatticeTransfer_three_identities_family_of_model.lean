-- Prove2me | Theorems.hex_96.hex_07.Thm_Formalism_MainNotions_LatticeTransfer_three_identities_family_of_model
-- name    : Formalism.MainNotions.LatticeTransfer.three_identities_family_of_model
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:21.163282+00:00
-- url     : https://prove2.me/theorems/9607d7c6-f4e1-5703-8d97-3964013cd3c1
-- title:
--   Lattice Transfer: three identities family of model
-- statement:
--   The Lattice Transfer construction uses the three identities family of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LatticeTransfer.lean#L376-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LatticeTransfer.lean#L376-L380

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Finset
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula

theorem Formalism.MainNotions.LatticeTransfer.three_identities_family_of_model {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (PL : DIV.Align.PrinLevF Fm) (TF : LocF Fm)
    (h : ThreeIdentitiesOnModelFamily Fm PL TF) (ht : ModIndF Fm PL TF) :
    ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) S κ, HidaSetting (Fm.D x i) (Fm.X x i) S κ → DIV.Align.LevB (PL x hx i) κ →
      adm6 (Fm.D x i) (Fm.X x i) (TF x hx i) S κ := by sorry
