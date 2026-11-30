-- Prove2me | Theorems.hex_91.hex_3b.Thm_Formalism_L2_Geo_BlockVandermondeForms_pairs_eq
-- name    : Formalism.L2.Geo.BlockVandermondeForms.pairs_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:00:38.032393+00:00
-- url     : https://prove2.me/theorems/913bd614-8ccc-52f3-99aa-f9297cf8d96d
-- title:
--   Block Vandermonde Forms: pairs eq
-- statement:
--   The Block Vandermonde Forms construction uses the pairs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean#L101-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean#L101-L119

import Definitions.hex_4b.hex_18.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_FlagIntegralKillsPowerSums
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Geo
open BlockVandermondeForms
open Formalism.L2.Geo.BlockVandermondeForms

theorem Formalism.L2.Geo.BlockVandermondeForms.pairs_eq {N : ℕ} (S : Finset (Fin N)) :
    ∑ a ∈ S, (S.filter (fun b => a < b)).card = S.card.choose 2 := by sorry
