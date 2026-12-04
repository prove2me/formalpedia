-- Prove2me | Theorems.hex_c3.hex_95.Thm_GlobalTheory_LocWeil_mt_comp
-- name    : GlobalTheory.LocWeil.mt_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:10:23.666688+00:00
-- url     : https://prove2.me/theorems/c3957d94-ad5c-5ebc-9dbf-0365c56a0569
-- title:
--   Loc Weil: mt comp
-- statement:
--   The Loc Weil construction uses the mt comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitFrames.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitFrames.lean#L91-L92

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_ca.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.MainNotions.KudlaSiegelWeil (Pl FinF FinE FF Over Split LocW Restr IntV)
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (ConjIsom basConj omTens toHom)
open Formalism.IndefR.Datum (IsHalf IsLatVac)
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LocWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.LocWeil.mt_comp (V : HSp D) (v : Pl D) (g : GA D V) :
    mt V (comp V v g) = idem D v • mt V g + (1 - idem D v) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) := by sorry
