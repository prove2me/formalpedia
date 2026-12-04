-- Prove2me | Theorems.hex_70.hex_dc.Thm_Formalism_IndefR_Seed_FrmC_diagonal_condition_of_split_lattice
-- name    : Formalism.IndefR.Seed.FrmC.diagonal_condition_of_split_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:55.85291+00:00
-- url     : https://prove2.me/theorems/70dc286f-f735-5cdb-81d3-eb4babca0733
-- title:
--   Frm C: diagonal condition of split lattice
-- statement:
--   The Frm C construction uses the diagonal condition of split lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L315-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L315-L321

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Seed.FrmC.diagonal_condition_of_split_lattice (D : D7) (hstar : ∀ x : D.host.E, IsIntegral ℤ x → IsIntegral ℤ (star x))
    (cm : CMData D.host.F D.host.E) (T : ℕ) (hT : T.Prime) (pz : D.host.E) (hpzI : IsIntegral ℤ pz)
    (hpz : star pz * pz = (T : D.host.E))
    (hy : ∃ y : D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F,
      Formalism.UG.sigR cm.sig (FiniteAdeleRing (𝓞 D.host.F) D.host.F) y * y = -1) (lam : D.host.E) (hlamI : IsIntegral ℤ lam)
    (hlam : lam + star lam = 1) (h : D.sp = spL D.R hstar cm T hT pz hpz hy lam hlam) : IsG2 D := by sorry
