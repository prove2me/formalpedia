-- Prove2me | Theorems.hex_cc.hex_1e.Thm_GlobalTheory_T_adelicRowsReading_transport_laterHeckeGaloisStage
-- name    : GlobalTheory.T.adelicRowsReading_transport_laterHeckeGaloisStage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:16:27.944828+00:00
-- url     : https://prove2.me/theorems/cc1ef0ae-b217-5347-97c2-6bd1f0151382
-- title:
--   T: adelic Rows Reading transport later Hecke Galois Stage
-- statement:
--   The T construction uses the adelic Rows Reading transport later Hecke Galois Stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicRowsReadingTransportLaterHeckeGaloisStageStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicRowsReadingTransportLaterHeckeGaloisStageStatement.lean#L13-L14

import Mathlib
import Definitions.hex_2e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRowsReadingTransportLaterHeckeGaloisStage
import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_17.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRowsReadingTransportLaterHeckeGaloisStageStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_13.hex_de.Thm_GlobalTheory_ZH_TorsCrd_cen
import Theorems.hex_b9.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicRowsReading_transport_laterHeckeGaloisStage : ∀ {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w} (x : St P) (N : NStage B w.C (P.q.W x.o.η x.o.hη)), GrpTrue N f → GrpAt (w.st (RowPk.Over.Z (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over))) w.I → (∀ eR, StdIso (w.st (RowPk.Over.Z (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over))) w.px eR → CenIs P.q.p N eR) → ∀ (m : Moved (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over)), m.Copy → m.Coh → ∀ (sg : SameGrp (B := B) (C := w.C) x.o.Z (RowPk.Over.Z (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over))) (s : Side0 (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over)), s.RR = x.s.RR → HEq s.jEE x.s.jEE → (∀ μ (c : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (w.D (RowPk.Over.Z (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over))).nd))) (c0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (w.D x.o.Z).nd))), (∀ g, (c0 : MonoidAlgebra ℂ (G0g (w.D x.o.Z).nd)).coeff g = (c : MonoidAlgebra ℂ (G0g (w.D (RowPk.Over.Z (⟨x.o.η, x.o.hη, x.o.V, x.o.S, N, x.o.G⟩ : P.q.Over))).nd)).coeff (sg.iso g)) → s.cen μ c = x.s.cen μ c0) → ∃ r : ReadPk m s, r.Pin ∧ HEq (repOf r.Y) (repOf x.r.Y) := by sorry
