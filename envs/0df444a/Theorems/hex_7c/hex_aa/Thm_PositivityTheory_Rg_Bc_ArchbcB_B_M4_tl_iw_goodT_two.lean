-- Prove2me | Theorems.hex_7c.hex_aa.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_tl_iw_goodT_two
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.tl_iw_goodT_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:21.489455+00:00
-- url     : https://prove2.me/theorems/7caa74fa-d88a-5ace-aeef-92947344d46c
-- title:
--   M4: tl iw good T two
-- statement:
--   The M4 construction uses the tl iw good T two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/TlContrOf.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/TlContrOf.lean#L18-L28

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_8b.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIwahoriFirstIdentityStatement
import Definitions.hex_2c.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwFacts
import Definitions.hex_f1.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_TlContrOf
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.tl_iw_goodT_two (n : ℕ) (θ : MulAut (GL (Fin n) k)) (t : GL (Fin n) k) (ht : t ∈ PositivityTheory.Lbc.Tor k n)
    (hinc : PositivityTheory.Lbc.IncrV k n t) (hθt : θ t ∈ PositivityTheory.Lbc.Tor k n) (hinc' : PositivityTheory.Lbc.IncrV k n (θ t))
    (hN : PositivityTheory.Lbc.IncrV k n (t * θ t)) : PositivityTheory.Lbc.GoodT k n (iwahori k (Fin n)) θ 2 t := by sorry
