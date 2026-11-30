-- Prove2me | Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq
-- name    : Formalism.BasicNotions.RowSide.RowLatticeBoundForBasis.kap_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:58:24.762318+00:00
-- url     : https://prove2.me/theorems/b7929c79-b668-5c69-bac8-e3e947880905
-- title:
--   Row Lattice Bound For Basis: kap eq
-- statement:
--   The Row Lattice Bound For Basis construction uses the kap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L178-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L178-L221

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open scoped BigOperators
open Formalism.BasicNotions.RowSide
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)

theorem Formalism.BasicNotions.RowSide.RowLatticeBoundForBasis.kap_eq {S : RowSide D EE} {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ EE} {ty : Fin n → D.what₂.FT} {kap : ℝ}
    (h : S.RowLatticeBoundForBasis b ty kap) (hn : 0 < n) : kap = S.kapOf ty := by sorry
