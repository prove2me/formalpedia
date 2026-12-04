-- Prove2me | Theorems.hex_b3.hex_ae.Thm_Formalism_L2_Ker_inst_ambD
-- name    : Formalism.L2.Ker.inst_ambD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:43.704872+00:00
-- url     : https://prove2.me/theorems/b3ae2542-c7e1-5af3-a91d-97783fd5446b
-- title:
--   Ker: inst amb D
-- statement:
--   The Ker construction uses the inst amb D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L165-L172

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_76.hex_3e.Thm_Formalism_L2_Ker_coupling_index_set_finite
import Theorems.hex_3d.hex_7c.Thm_Formalism_L2_Ker_kerEquivC_of
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)

theorem Formalism.L2.Ker.inst_ambD (hm : m2 + 1 < R.m) (hT : 0 < Pr.T u) (hq : MuqTie Ch sel mu cst) (hTh : ThHypD W Ch sel mu cst A u m2)
    (b : L.β (m2 + 1)) (P : LevFam X.E X.K R.r Pr.vGs)
    (hK : KerHypOn W Ch sel mu cst L A u m2 b (coupling_index_set_finite sel mu cst L u m2 b) P)
    (hlev : (cst.sharp = false ∧ P = rP0 Ch) ∨ (cst.sharp = true ∧ P = rPsymF Ch)) :
    ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2) ∧
      (chKerC W Ch sel mu cst L A u m2 b (coupling_index_set_finite sel mu cst L u m2 b) P (kerEquivC_of W Ch sel mu cst L A u m2 b _ P hK)).Shape
        (chTh W Ch sel mu cst A u m2) := by sorry
