-- Prove2me | Theorems.hex_bd.hex_af.Thm_P2M_Formalism_L2_Ker_mem_localization_of_smul_mem__6538a4e135d8
-- name    : P2M_Formalism_L2_Ker_mem_localization_of_smul_mem__6538a4e135d8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:38:57.183499+00:00
-- url     : https://prove2.me/theorems/bdaf1d72-e5aa-5e17-8f7c-cefa2a23374e
-- title:
--   P2 M Formalism L2 Ker mem localization of smul mem  6538a4e135d8: P2 M Formalism L2 Ker mem localization of smul mem  6538a4e135d8
-- statement:
--   The P2 M Formalism L2 Ker mem localization of smul mem  6538a4e135d8 construction uses the P2 M Formalism L2 Ker mem localization of smul mem  6538a4e135d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/PenultimateKernelDiamondInvariant.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/PenultimateKernelDiamondInvariant.lean#L126-L129

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem P2M_Formalism_L2_Ker_mem_localization_of_smul_mem__6538a4e135d8 (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E n)) {s : 𝓞 E} (hs : s ∉ P.asIdeal) {z : Sp E n}
    (h : s • z ∈ localization₂ P.asIdeal M) : z ∈ localization₂ P.asIdeal M := by sorry

alias «Formalism».«L2».«Ker».«mem_localization_of_smul_mem'» := P2M_Formalism_L2_Ker_mem_localization_of_smul_mem__6538a4e135d8
