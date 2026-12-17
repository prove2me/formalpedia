-- Prove2me | Theorems.hex_89.hex_92.Thm_GlobalTheory_FrameCompact_inv_entry_continuousOn
-- name    : GlobalTheory.FrameCompact.inv_entry_continuousOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:07:52.183273+00:00
-- url     : https://prove2.me/theorems/899212b6-f76c-5e05-9c5c-7846264f2d2c
-- title:
--   Frame Compact: inv entry continuous On
-- statement:
--   The Frame Compact construction uses the inv entry continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivEntryContinuousOn.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivEntryContinuousOn.lean#L27-L31

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivEntryContinuousOn
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open scoped ComplexOrder ContDiff
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.FrameCompact
variable {D n : ℕ} {V : Set (Fin D → ℂ)} {F : (Fin D → ℂ) → Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.FrameCompact.inv_entry_continuousOn (hF : IsPosFrame V F) (a c : Fin n) :
    ContinuousOn (fun z => ((F z)ᵀ)⁻¹ a c) V := by sorry
