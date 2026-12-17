-- Prove2me | Theorems.hex_b9.hex_1d.Thm_GlobalTheory_RootWeight_wtOf_rootLetter
-- name    : GlobalTheory.RootWeight.wtOf_rootLetter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:59.298455+00:00
-- url     : https://prove2.me/theorems/b91d6af1-dbea-5667-9ecc-a6be2b3d2bc1
-- title:
--   Root Weight: wt Of root Letter
-- statement:
--   The Root Weight construction uses the wt Of root Letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedBoundaryDivisorSum.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedBoundaryDivisorSum.lean#L13-L35

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_84.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSum
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootWeight

theorem GlobalTheory.RootWeight.wtOf_rootLetter {D : D7} (O : Setup D) (la : D.what₂.Tau → Fin O.N → ℤ) (x : DV.Rt D.what₂.Tau O.N) :
    (GlobalTheory.AllWt.wtOf O.S.Dw (O.S.wt O.L la) 0).1
                 ((GlobalTheory.RootSum.rootLetter O.S x).1, ((GlobalTheory.RootSum.rootLetter O.S x).2 : ℕ)) =
      (if (x.2 : ℕ) < O.S.Dw.p then 1 else -1 : ℤ) * la x.1 x.2 := by sorry
