-- Prove2me | Theorems.hex_77.hex_43.Thm_GlobalTheory_QuasiPshTransfer_isPshExt_comp
-- name    : GlobalTheory.QuasiPshTransfer.isPshExt_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:38.339519+00:00
-- url     : https://prove2.me/theorems/77439dfb-c02e-55ff-89a2-224a4bf23215
-- title:
--   Quasi Psh Transfer: is Psh Ext comp
-- statement:
--   The Quasi Psh Transfer construction uses the is Psh Ext comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiPshFormPsh.lean#L120-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiPshFormPsh.lean#L120-L132

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshOfLocallyIsPsh
import Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalytic
import Definitions.hex_3d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCongrOn
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_1b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPshFormPsh
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_85.hex_85.Thm_ReciprocityTheory_AnForm_A_isPsh_sup_thm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory Set GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ProjVar Formalism.L2.Pj Formalism.L2.Geo GlobalTheory
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.QuasiPshTransfer
open GlobalTheory.Published (IsPshExt)
open ReciprocityTheory.AnForm.A (IsPsh isPsh_iff_isLeviPsh_thm isPsh_sup_thm)

theorem GlobalTheory.QuasiPshTransfer.isPshExt_comp {D D' : ℕ} {U : Set (Fin D → ℂ)} {V : Set (Fin D' → ℂ)}
    {v : (Fin D → ℂ) → EReal} {h : (Fin D' → ℂ) → (Fin D → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hv : IsPshExt U v) (hh : AnalyticOnNhd ℂ h V) (hm : Set.MapsTo h V U)
    (ho : ∀ N ⊆ V, IsOpen N → IsOpen (h '' N)) : IsPshExt V (v ∘ h) := by sorry
