-- Prove2me | Theorems.hex_ac.hex_20.Thm_P2M_Formalism_L2_Ker_conjP_conjP__8823465125e0
-- name    : P2M_Formalism_L2_Ker_conjP_conjP__8823465125e0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:47.611919+00:00
-- url     : https://prove2.me/theorems/ac2061a3-f429-54b1-a95e-aa62cf9ee13c
-- title:
--   P2 M Formalism L2 Ker conj P conj P  8823465125e0: P2 M Formalism L2 Ker conj P conj P  8823465125e0
-- statement:
--   The P2 M Formalism L2 Ker conj P conj P  8823465125e0 construction uses the P2 M Formalism L2 Ker conj P conj P  8823465125e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L271-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L271-L275

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem P2M_Formalism_L2_Ker_conjP_conjP__8823465125e0 (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry

alias «Formalism».«L2».«Ker».«conjP_conjP'» := P2M_Formalism_L2_Ker_conjP_conjP__8823465125e0
