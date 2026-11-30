-- Prove2me | Theorems.hex_c7.hex_72.Thm_PalomarZF207_internal_tm_decode_from_scans
-- name    : PalomarZF207.internal_tm_decode_from_scans
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-27T16:47:54.011132+00:00
-- url     : https://prove2.me/theorems/c772e22f-f283-4250-938c-6256ca0ab58b
-- title:
--   Internalized register gadgets and decodeLBits soundness from the scan-loop bundle
-- statement:
--   In every nonempty model $(V, E)$ of $\mathrm{ZF}$, given the scan-loop bundle $\mathrm{InternalScanBundle}_E$, the 207-state Turing machine faithfully implements every register-machine instruction decoded by `decodeLBits`:
--
--   $$
--   \forall (V, E) \models \mathrm{ZF},\quad \mathrm{InternalScanBundle}_E \implies \mathrm{InternalRegMachine}_E.
--   $$
--
--   This composes the scan-loop primitives into all seven register-tape gadgets (zero-reset, fill-and-back, register marking across the 9-register skip chain, increment with trailing-garbage extension, nonzero decrement, zero-branch decrement with leftward shift, and erase-and-reset), proves soundness of the finite-step symbolic helpers (`runBits`, `returnTo74From3`, `returnTo74From2`, `finishEraseBits`), and establishes all four clauses (`goto`, `inc`, `dec`, `halt`) of `InternalRegMachine E`.
-- source:
--   James Chang, Nonhalting and ZF-independence for a 207-state Turing machine, Sections 2 and 6 (register gadgets and decoder soundness over models of ZF)

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_dc.hex_c3.Def_palomar_zf207_internal_tm
import Definitions.hex_a9.hex_d6.Def_palomar_zf207_tm_check
import Definitions.hex_f1.hex_cc.Def_palomar_zf207_internal_rm
import Definitions.hex_12.hex_92.Def_palomar_zf207_tm_gadgets

namespace PalomarZF207
theorem internal_tm_decode_from_scans :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      PalomarZF207TMGadgets.InternalScanBundle E →
      PalomarZF207InternalRM.InternalRegMachine E := by sorry
end PalomarZF207
