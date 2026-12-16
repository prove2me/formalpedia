-- Prove2me | Theorems.hex_66.hex_a6.Thm_GlobalTheory_Transport_Pen_psiAt_frames
-- name    : GlobalTheory.Transport.Pen.psiAt_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:03:14.865542+00:00
-- url     : https://prove2.me/theorems/66a684c5-aa13-5e76-b1d7-c128b7593bb2
-- title:
--   Pen: psi At frames
-- statement:
--   The Pen construction uses the psi At frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiAtTransport.lean#L264-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiAtTransport.lean#L264-L288

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_56.hex_e0.Thm_PI_QnHermHaar_repY
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}

theorem GlobalTheory.Transport.Pen.psiAt_frames (hX : X.Ok) (hPr : Pr.Ok) (hL : L.Ok Ch sel mu cst G m2) (al : L.β m2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    {u : Pr.Word} {F : Type} [Field F] [NumberField F] [Algebra F X.E] {hc : CMData F X.E}
    (p q : PtAt R sel mu cst u m2) (p' q' : PtAt R sel mu cst u (m2 + 1)) {k y : GL (Fin (R.N m2)) (AfE F X.E)}
    {k' y' : GL (Fin (R.N (m2 + 1))) (AfE F X.E)} (hp : IsPtOf hc k p.1.1) (hN : p.1.1.deco.1.N = stdLat X.E _)
    (hp' : IsPtOf hc k' p'.1.1) (hN' : p'.1.1.deco.1.N = stdLat X.E _) (hq : IsPtOf hc (y * k) q.1.1)
    (hq' : IsPtOf hc (y' * k') q'.1.1) (h : cosetIn q' = cosetIn p') {x x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))}
    (hx : Lt Valued.v (ColAd.locM P.1 y'⁻¹ * homM P.1 x * ColAd.locM P.1 y - homM P.1 x₀)) :
    PsiAt Ch sel mu cst m2 P (L.h m2 al P) (inFr (frsF sel mu p.1.1 P) (frsF sel mu p'.1.1 P) x₀)
        ((frsF sel mu p'.1.1 P).symm (repY p'.1.2)) =
      PsiAt Ch sel mu cst m2 P (L.h m2 al P) (inFr (frsF sel mu q.1.1 P) (frsF sel mu q'.1.1 P) x)
        ((frsF sel mu q'.1.1 P).symm (repY q'.1.2)) := by sorry
